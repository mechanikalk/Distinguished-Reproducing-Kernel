import ParticleTraceReturn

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

/-- Keep both labels of the marked frame through multiplication.
    The same point gives unit readings on the two coordinates,
    the two quadratics and the two cubics. The mixed quadratic
    has a perpendicular frame of zeros and a resolved line. -/
theorem particle_joint_frame (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) :
    ∃ x F' G' A' B' D' U', PairResolution Q e o F' G' ∧
      (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧ (∀ y a, G' y a ↔ ap_value Q e o y f a) ∧
      PowerSpace Q e o K e F' ∧ PowerSpace Q e o K e G' ∧
      PowerSpace Q e o K r A' ∧ PowerSpace Q e o K r B' ∧
      PowerSpace Q e o K t D' ∧ PowerSpace Q e o K t U' ∧ AxisWeight Q e o K L e B' ∧
      F' x e ∧ G' x e ∧ A' x e ∧ B' x e ∧ D' x e ∧ U' x e ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧
      B' o o ∧ FrameZeros Q e o B' ∧ ResolvedLine Q e o K L B' ∧
      ResolvedLine Q e o K L F' ∧ ResolvedLine Q e o K L A' ∧
      ResolvedLine Q e o K L D' ∧ ResolvedLine Q e o K L U' := by
  obtain ⟨x,F',G',pair,first,second,fx,gx,pf,wf,pg,wg⟩ := particle_line_basis w kc lp two three
  obtain ⟨A',B',_,D',U',_,_,sa,sb,_,sd,su,_,_,ff,fg,_,fa,fb,_⟩ :=
    particle_line_products w kc two three first second
  have oo := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨pa,wa⟩ := particle_line_add w kc two three pf pf sa ff wf wf two oo
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨pb,wb⟩ := particle_line_add w kc two three pf pg sb fg wf wg two oe
  have er := an_swap w three
  obtain ⟨pd,wd⟩ := particle_line_add w kc two three pf pa sd fa wf wa er oo
  obtain ⟨pu,wu⟩ := particle_line_add w kc two three pf pb su fb wf wb er oe
  have ax := particle_line_unit_product w kc two three sa ff fx fx
  have bx := particle_line_unit_product w kc two three sb fg fx gx
  have dx := particle_line_unit_product w kc two three sd fa fx ax
  have ux := particle_line_unit_product w kc two three su fb fx bx
  have bo := (particle_orbit_product_zero w kc two three pf.1 pg.1 sb fg o).mpr
    (.inl ((first o o).mpr (ap_zero w e)))
  have base := particle_primitive_basis w
  have swap := (particle_product_pair w kc lp base.2.2.1 base.2.1 second first).mpr
    (ap_swap w base.2.2.2 am_star_zero)
  obtain ⟨_,_,frame,_,line,_⟩ := particle_product_line w kc lp two three four
    ⟨G',pair⟩ ⟨F',swap⟩ pb fg
  exact ⟨x,F',G',A',B',D',U',pair,first,second,pf,pg,pa,pb,pd,pu,wb,fx,gx,ax,bx,dx,ux,
    ff,fg,fa,fb,bo,frame.mpr pair,line.mpr (.inr pair),
    particle_orbit_marked w kc lp pf ⟨x,e,fx,am_one_live w⟩ wf,
    particle_orbit_marked w kc lp pa ⟨x,e,ax,am_one_live w⟩ wa,
    particle_orbit_marked w kc lp pd ⟨x,e,dx,am_one_live w⟩ wd,
    particle_orbit_marked w kc lp pu ⟨x,e,ux,am_one_live w⟩ wu⟩

#print axioms particle_joint_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
