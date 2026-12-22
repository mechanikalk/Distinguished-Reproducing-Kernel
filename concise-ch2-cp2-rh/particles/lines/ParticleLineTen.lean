import ParticleLineBasis
import ParticleLineProducts
import ParticleLineAdd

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

/-- The same two primitive readings generate all the listed
    positions. Every witness is live at one and the same point.
    The two ways of forming either mixed cubic agree everywhere. -/
theorem particle_line_ten (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ x H' F' G' A' B' C' D' U' V' W',
      let hit := fun j n S' => PowerSpace Q e o K j S' ∧ AxisWeight Q e o K L n S' ∧ S' x e
      PairResolution Q e o F' G' ∧ (∀ y a, F' y a ↔ ap_value Q e o y e a) ∧
      (∀ y, H' y e) ∧ hit o o H' ∧ hit e o F' ∧ hit e e G' ∧
      hit r o A' ∧ hit r e B' ∧ hit r r C' ∧
      hit t o D' ∧ hit t e U' ∧ hit t r V' ∧ hit t t W' ∧
      SectionProduct Q e o F' F' A' ∧ SectionProduct Q e o F' G' B' ∧ SectionProduct Q e o G' G' C' ∧
      SectionProduct Q e o F' A' D' ∧ SectionProduct Q e o F' B' U' ∧ SectionProduct Q e o F' C' V' ∧
      SectionProduct Q e o G' C' W' ∧ SectionProduct Q e o G' A' U' ∧ SectionProduct Q e o G' B' V' := by
  obtain ⟨H',ph,wh,all⟩ := particle_line_constant w kc lp two three
  obtain ⟨x,F',G',pair,first,second,fx,gx,pf,wf,pg,wg⟩ := particle_line_basis w kc lp two three
  obtain ⟨A',B',C',D',U',V',W',sa,sb,sc,sd,su,sv,sw,ff,fg,gg,fa,fb,fc,gc,ga,gb⟩ :=
    particle_line_products w kc two three first second
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have oo := (zero o).1
  have oe := (zero e).1
  have er := an_swap w three
  obtain ⟨pa,wa⟩ := particle_line_add w kc two three pf pf sa ff wf wf two oo
  obtain ⟨pb,wb⟩ := particle_line_add w kc two three pf pg sb fg wf wg two oe
  obtain ⟨pc,wc⟩ := particle_line_add w kc two three pg pg sc gg wg wg two two
  obtain ⟨pd,wd⟩ := particle_line_add w kc two three pf pa sd fa wf wa er oo
  obtain ⟨pu,wu⟩ := particle_line_add w kc two three pf pb su fb wf wb er oe
  obtain ⟨pv,wv⟩ := particle_line_add w kc two three pf pc sv fc wf wc er (zero r).1
  obtain ⟨pw,ww⟩ := particle_line_add w kc two three pg pc sw gc wg wc er er
  have ax := particle_line_unit_product w kc two three sa ff fx fx
  have bx := particle_line_unit_product w kc two three sb fg fx gx
  have cx := particle_line_unit_product w kc two three sc gg gx gx
  exact ⟨x,H',F',G',A',B',C',D',U',V',W',pair,first,all,
    ⟨ph,wh,all x⟩,⟨pf,wf,fx⟩,⟨pg,wg,gx⟩,⟨pa,wa,ax⟩,⟨pb,wb,bx⟩,⟨pc,wc,cx⟩,
    ⟨pd,wd,particle_line_unit_product w kc two three sd fa fx ax⟩,
    ⟨pu,wu,particle_line_unit_product w kc two three su fb fx bx⟩,
    ⟨pv,wv,particle_line_unit_product w kc two three sv fc fx cx⟩,
    ⟨pw,ww,particle_line_unit_product w kc two three sw gc gx cx⟩,
    ff,fg,gg,fa,fb,fc,gc,ga,gb⟩

#print axioms particle_line_ten
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
