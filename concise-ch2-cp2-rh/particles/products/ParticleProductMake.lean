import ParticleOrbitReturn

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

/-- Two arbitrary first-order readings multiply inside the compact span.
    In recovered frame coordinates the middle coefficient receives both
    cross terms. The calculation includes blank and proportional inputs. -/
theorem particle_product_make (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (pf : PowerSpace Q e o K e F') (pg : PowerSpace Q e o K e G') :
    ∃ H', PowerSpace Q e o K r H' ∧ SectionProduct Q e o F' G' H' := by
  obtain ⟨y,fy⟩ := (particle_primitive_label w kc two three).mp pf
  obtain ⟨z,gz⟩ := (particle_primitive_label w kc two three).mp pg
  obtain ⟨u,v,ru,rv,first⟩ := particle_frame_pair w y
  obtain ⟨p,q,rp,rq,second⟩ := particle_frame_pair w z
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,up,_⟩ := am_total w ru p
  obtain ⟨U,uq,_⟩ := am_total w ru q
  obtain ⟨V,vp,_⟩ := am_total w rv p
  obtain ⟨N,vq,_⟩ := am_total w rv q
  obtain ⟨J,uv⟩ := add U V
  have rj := an_sum_axis w (am_closed w uq rq) (am_closed w vp rp) uv
  obtain ⟨H',sh,ph,fit⟩ := (particle_block_realize w kc two three).2.1 I J N
    (am_closed w up rp) rj (am_closed w vq rq)
  refine ⟨H',⟨sh,ph⟩,?_⟩
  intro x i j k fi gj hk
  obtain ⟨a,b,point⟩ := particle_frame_at w x
  obtain ⟨A,B,C,D,E,F,G,terms⟩ := particle_plane_terms w point.1 point.2.1
  obtain ⟨h,hh,read⟩ := fit x A B C o ⟨a,b,D,E,F,G,point,terms,am_refl⟩
  obtain ⟨aa,ab,bb,_⟩ := terms
  obtain ⟨m,au,_⟩ := am_total w point.1 u
  obtain ⟨n,bv,_⟩ := am_total w point.2.1 v
  obtain ⟨s,mn⟩ := add m n
  obtain ⟨l,ap,_⟩ := am_total w point.1 p
  obtain ⟨d,bq,_⟩ := am_total w point.2.1 q
  obtain ⟨g,ld⟩ := add l d
  have fs := first x a b m n s point au bv mn
  have gg := second x a b l d g point ap bq ld
  obtain ⟨Z,sg,_⟩ := am_total w fs.1 g
  obtain ⟨X₁,ai,_⟩ := am_total w (am_closed w aa point.1) I
  obtain ⟨X₂,bu,_⟩ := am_total w (am_closed w ab point.2.1) U
  obtain ⟨Y₂,bv',_⟩ := am_total w (ad_axis w bu) V
  obtain ⟨X₃,cn,_⟩ := am_total w (am_closed w bb point.2.1) N
  obtain ⟨Y,cross⟩ := add X₂ Y₂
  obtain ⟨W,front⟩ := add X₁ Y
  obtain ⟨R,ends⟩ := add X₁ X₃
  have full := az_expand w mn ld sg (aq_quad w aa up au ap ai)
    (aq_quad w ab uq au bq bu) (aq_quad w (aq_comm w ab point.2.1) vp bv ap bv')
    (aq_quad w bb vq bv bq cn) cross front
  have back := an_swap w (az_rotate w (an_swap w front) ends full)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have summed : Blend Q e o A B C o I J N o Z :=
    ⟨X₁,Y,X₃,o,R,Y,ai,particle_merge w uv bu bv' cross,cn,am_zero_left,ends,(zero Y).2,back⟩
  exact am_move w sg (ap_unique w fs ((fy x i).mp fi)) (ap_unique w gg ((gz x j).mp gj))
    (am_trans (particle_blend_same w summed read) (particle_section_single w kc two three sh hh hk))

#print axioms particle_product_make
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
