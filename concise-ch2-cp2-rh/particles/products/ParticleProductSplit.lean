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

/-- A resolved quadratic either vanishes on a perpendicular frame or
    comes by shared motion from a square. The latter transports closure
    of the blank readings under addition. No factorization is assumed. -/
theorem particle_product_split (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (hit : ResolvedLine Q e o K L H') :
    AdditiveZeros Q o H' ∨ FrameZeros Q e o H' := by
  obtain ⟨_,_,_,_,split⟩ := particle_orbit_split w kc lp two three four
    (show SectionOrder Q e o K r from ⟨H',ph.1,hit.2.1,ph.2⟩)
  rcases split H' hit ph with ⟨neg,_⟩|⟨frame,_⟩
  · obtain ⟨x,F',G',pair,first,second,fx,_,pf,wf,_,_⟩ := particle_line_basis w kc lp two three
    obtain ⟨A',_,_,_,_,_,_,sa,_,_,_,_,_,_,ff,_⟩ := particle_line_products w kc two three first second
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    obtain ⟨pa,wa⟩ := particle_line_add w kc two three pf pf sa ff wf wf two (zero o).1
    have ax := particle_line_unit_product w kc two three sa ff fx fx
    have marked := particle_orbit_marked w kc lp pa ⟨x,e,ax,am_one_live w⟩ wa
    have no : ¬ FrameZeros Q e o A' := by
      have blank : ∀ y, A' y o → F' y o := by
        intro y ay
        exact ((particle_orbit_product_zero w kc two three pf.1 pf.1 sa ff y).mp ay).elim
          (fun fy => fy) (fun fy => fy)
      rintro ⟨u,v,basis,au,av⟩
      exact particle_orbit_axis w pair ⟨u,v,basis,blank u au,blank v av⟩
    have move := (particle_orbit_class w kc lp two three four marked hit).mpr
      ⟨⟨r,pa,ph⟩,fun z => (no z).elim,fun z => (neg z).elim⟩
    exact .inl (particle_orbit_additive w kc lp two three sa ph.1 move
      (particle_orbit_square w kc two three pf.1 sa first ff))
  exact .inr frame

#print axioms particle_product_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
