import ParticleOrbitClass
import ParticleOrbitOblique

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

/-- Even among homogeneous sections a scalar response at a
    moving unit does not follow solely from being a live state.
    Compare the sum of a square and a mixed product with the square. -/
theorem particle_orbit_outside (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ S', PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
      ¬ AdditiveZeros Q o S' ∧ ¬ FrameZeros Q e o S' ∧ ¬ ResolvedLine Q e o K L S' := by
  obtain ⟨x,F',G',pair,first,second,fx,_,pf,wf,pg,_⟩ := particle_line_basis w kc lp two three
  obtain ⟨A',B',_,_,_,_,_,sa,sb,_,_,_,_,_,ff,fg,_⟩ := particle_line_products w kc two three first second
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨pa,wa⟩ := particle_line_add w kc two three pf pf sa ff wf wf two (zero o).1
  have pb : PowerSpace Q e o K r B' := ⟨sb,particle_product_power w kc two three pf pg sb fg two⟩
  have ax := particle_line_unit_product w kc two three sa ff fx fx
  have marked := particle_orbit_marked w kc lp pa ⟨x,e,ax,am_one_live w⟩ wa
  have closed := particle_orbit_square w kc two three pf.1 sa first ff
  have na : ¬ FrameZeros Q e o A' := by
    have blank : ∀ y, A' y o → F' y o := fun y hit =>
      ((particle_orbit_product_zero w kc two three pf.1 pf.1 sa ff y).mp hit).elim
        (fun z => z) (fun z => z)
    rintro ⟨u,v,frame,au,av⟩
    exact particle_orbit_axis w pair ⟨u,v,frame,blank u au,blank v av⟩
  obtain ⟨S',ps,live,openZeros,ns⟩ := particle_orbit_oblique w kc lp two three first second pa pb ff fg
  refine ⟨S',ps,live,openZeros,ns,?_⟩
  intro resolved
  have same : FrameZeros Q e o A' ↔ FrameZeros Q e o S' :=
    ⟨fun z => (na z).elim,fun z => (ns z).elim⟩
  have move := (particle_orbit_class w kc lp two three four marked resolved).mpr ⟨⟨r,pa,ps⟩,same⟩
  exact openZeros (particle_orbit_additive w kc lp two three sa ps.1 move closed)

#print axioms particle_orbit_outside
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
