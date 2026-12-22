import ParticleProductPull
import ParticleProductFrame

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

/-- Two equal thermal reports adding to the quadratic order give
    precisely the shared orbit selected by perpendicular zeros. -/
theorem particle_product_thermal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ph : PowerSpace Q e o K r H') (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o) :
    FrameZeros Q e o H' ↔ ∃ n S', rc_count Q e o n ∧ ShellProjection Q e o r n ∧ IntrinsicSum Q n n r ∧
        PowerSpace Q e o K r S' ∧ (∃ x z, S' x z ∧ ¬ SameRow Q z o) ∧
        AxisWeight Q e o K L n S' ∧ SharedRay Q e o K L S' H' := by
  have order : SectionOrder Q e o K r := ⟨H',ph.1,live,ph.2⟩
  have one : SectionOrder Q e o K e := (particle_spectrum w kc two three).mpr (.inr (.inl am_refl))
  constructor
  · rintro ⟨u,v,frame,hu,hv⟩
    obtain ⟨R',kr,lr,eu,fv⟩ := frame_action w kc lp (particle_primitive_basis w) frame
    obtain ⟨S',ps,ws,move⟩ := particle_product_pull w kc lp two three four kr lr eu fv ph hu hv
    obtain ⟨y,z,hy,nz⟩ := live
    obtain ⟨x,xy⟩ := kr.onto y
    have ls : ∃ p q, S' p q ∧ ¬ SameRow Q q o := ⟨x,z,(move xy z).mpr hy,nz⟩
    have report := (particle_line_reports w kc lp two three four order e).mpr ⟨one,S',ps,ls,ws⟩
    exact ⟨e,S',report.1,report.2,two,ps,ls,ws,particle_orbit_motion w kc two three ph.1 kr lr move⟩
  rintro ⟨n,S',_,_,nn,ps,ls,weight,move⟩
  have ws : AxisWeight Q e o K L e S' := by
    intro R' kr lr fix a phase
    obtain ⟨b,pow,gain⟩ := weight R' kr lr fix a phase
    exact ⟨b,rpow_move w pow am_refl (ri_half_unique w nn two am_refl) am_refl,gain⟩
  obtain ⟨x,F',G',pair,first,second,fx,gx,pf,wf,pg,wg⟩ := particle_line_basis w kc lp two three
  obtain ⟨_,B',_,_,_,_,_,_,sb,_,_,_,_,_,_,fg,_⟩ := particle_line_products w kc two three first second
  have oe := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  obtain ⟨pb,wb⟩ := particle_line_add w kc two three pf pg sb fg wf wg two oe
  have bx := particle_line_unit_product w kc two three sb fg fx gx
  obtain ⟨a,ratio,_⟩ := particle_line_ratio w kc lp two three four order pb ps
    ⟨x,e,bx,am_one_live w⟩ one wb ws
  have bs := particle_orbit_ratio w kc lp two three sb ps.1 ls ratio
  have blank := particle_orbit_product_zero w kc two three pf.1 pg.1 sb fg
  have base := particle_primitive_basis w
  have zb := (particle_product_frame w kc lp base.2.1 base.2.2.1 first second blank).mpr pair
  have zs := (particle_orbit_zeros w kc lp two three sb ps.1 bs).mp zb
  exact (particle_orbit_zeros w kc lp two three ps.1 ph.1 move).mp zs

#print axioms particle_product_thermal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
