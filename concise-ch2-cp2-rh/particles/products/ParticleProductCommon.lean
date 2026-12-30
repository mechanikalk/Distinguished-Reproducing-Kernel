import ParticleProductLive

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

/-- A common direction of scalar response passes through the
    pointwise product. The two multipliers may differ. -/
theorem particle_product_common (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (uu : ap_value Q e o u u e) (vv : ap_value Q e o v v e)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (ph : PowerSpace Q e o K r H') (prod : SectionProduct Q e o F' G' H')
    (joint : ∃ i, ap_value Q e o i i e ∧ LineAt Q e o K L i F' ∧ LineAt Q e o K L i G') :
    ResolvedLine Q e o K L H' := by
  have pf := (particle_primitive_label w kc two three).mpr ⟨u,first⟩
  have pg := (particle_primitive_label w kc two three).mpr ⟨v,second⟩
  have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 ph.1 prod
  have live := particle_product_live w uu vv first second blank
    (fun x => (particle_span w kc two three ph.1 x).1)
    (fun _ _ hx => particle_section_rows w kc ph.1 hx)
  obtain ⟨i,ii,left,right⟩ := joint
  obtain ⟨s,turn⟩ := turn_exists w
  obtain ⟨l,_,pow,_⟩ := rpow_total w (turn_axis w turn) (rc_succ (count_one w) two)
  refine ⟨ph.1,live,⟨s,l,turn,particle_power_gain w ph.2 pow⟩,i,ii,?_⟩
  intro R' kr lr fix
  obtain ⟨a,fa⟩ := left R' kr lr fix
  obtain ⟨b,gb⟩ := right R' kr lr fix
  obtain ⟨z,uz⟩ := kr.total u
  obtain ⟨p,fz⟩ := (particle_span w kc two three pf.1 z).1
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w (fa u z e p uz ((first u e).mpr uu) fz)) b
  refine ⟨c,?_⟩
  intro x y m n xy hm hn
  obtain ⟨d,fx⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨g,gx⟩ := (particle_span w kc two three pg.1 x).1
  obtain ⟨h,fy⟩ := (particle_span w kc two three pf.1 y).1
  obtain ⟨j,gy⟩ := (particle_span w kc two three pg.1 y).1
  exact aq_quad w (fa x y d h xy fx fy) (gb x y g j xy gx gy)
    ab (prod x d g m fx gx hm) (prod y h j n fy gy hn)

#print axioms particle_product_common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
