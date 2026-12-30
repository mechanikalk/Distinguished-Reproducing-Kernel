import ParticleAreaReturn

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

/-- Exchange the two inputs in the polarized reading of a quadratic.
    The area stays the same because the two section values simply
    exchange places in the sum. -/
theorem particle_closure_polar (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H')
    (xu : AreaOutput Q e o f H' x u) (yv : AreaOutput Q e o f H' y v)
    (ud : wa Q e f o u y d) : wa Q e f o v x d := by
  have law := an_group w
  obtain ⟨z,a,b,c,h,p,xy,xa,yb,zc,uy,ah,pb⟩ := xu y
  obtain ⟨Z,B,A,C,D,E,yx,yB,xA,zC,vx,bD,ea⟩ := yv x
  have ac := particle_section_single w kc two three ph.1 xA xa
  have bc := particle_section_single w kc two three ph.1 yB yb
  have cc := particle_section_single w kc two three ph.1 zC
    (particle_partner_input w kc ph.1 zc (law.single xy (an_swap w yx)))
  obtain ⟨s,bh⟩ := law.reversible.toProbeSum.total b h
  have sa := defect_assoc w bh (an_swap w ah) (an_swap w pb)
  have es := law.cancel (an_swap w ((ag_rows w am_refl ac cc).mp ea)) (an_swap w sa) am_refl
  have dh := law.cancel ((ag_rows w bc am_refl es).mp bD) bh am_refl
  exact wa_compat w vx am_refl am_refl (am_trans dh (wa_unique w uy ud))

/-- Whenever one order of composition is itself the area map of a
    quadratic, exchanging the order negates the output everywhere.
    No orbit, normalization, or particular product section is prescribed. -/
theorem particle_closure_symmetry (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (compose : ∀ a u p, AreaOutput Q e o f I' a u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' a p) :
    ∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o := by
  intro a u v p q au av up vq
  have law := an_group w
  obtain ⟨s,pq⟩ := law.reversible.toProbeSum.total p q
  have blank : ∀ y, wa Q e f o s y o := by
    intro y
    obtain ⟨k,yk,_⟩ := particle_area_total w kc two three pi y
    obtain ⟨z,kz,_⟩ := particle_area_total w kc two three ph k
    obtain ⟨d,py⟩ := wa_total w p y
    obtain ⟨_,dn,_⟩ := law.inverse d
    have ku := particle_closure_polar w kc two three pi up yk py
    have za := particle_closure_polar w kc two three ph au kz (wa_flip w ku dn)
    have qy := particle_closure_polar w kc two three pj (compose y k z yk kz) (compose a v q av vq) za
    exact wa_add w py qy pq dn
  have oo := (law.reversible.toProbeSum.zero (ra_origin w) o).1
  have so := frame_separates w (particle_primitive_basis w) (wa_read w (blank f)) (ap_zero w e)
    (wa_other w (wa_flip w (blank e) oo)) (ap_zero w f)
  exact (ag_rows w am_refl am_refl so).mp pq

#print axioms particle_closure_polar
#print axioms particle_closure_symmetry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
