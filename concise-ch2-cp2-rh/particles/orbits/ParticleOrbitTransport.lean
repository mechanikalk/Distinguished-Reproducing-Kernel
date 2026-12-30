import ParticleOrbitPower
import ParticleOrbitReference
import ParticleOrbitRay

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

theorem particle_orbit_marked (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (weight : AxisWeight Q e o K L n F') : ResolvedLine Q e o K L F' := by
  obtain ⟨i,turn⟩ := turn_exists w
  obtain ⟨x,z,fx,nz⟩ := live
  obtain ⟨_,_,pow,_,_⟩ := sf.2 e x x z am_one_left fx
  obtain ⟨u,_,iu,_⟩ := rpow_total w (turn_axis w turn) (rpow_count pow)
  refine ⟨sf.1,⟨x,z,fx,nz⟩,⟨i,u,turn,particle_power_gain w sf.2 iu⟩,e,ap_scalar w am_unit,?_⟩
  intro R' kr lr fix
  obtain ⟨s,_,phase,_⟩ := particle_line_phase w kc lp kr fix
  obtain ⟨h,_,gain⟩ := weight R' kr lr fix s phase
  exact ⟨h,gain⟩

theorem particle_orbit_preserve (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (hit : ResolvedLine Q e o K L F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') : ResolvedLine Q e o K L G' := by
  obtain ⟨j,order,sf,_⟩ := particle_orbit_order w kc lp two three four hit
  have pg := particle_orbit_power w kc lp two three sf sg move
  obtain ⟨u,unit,line⟩ := hit.2.2.2
  have target := particle_orbit_push w kc lp two three sf.1 move unit line
  obtain ⟨i,turn⟩ := turn_exists w
  have count := ((particle_order_range w kc two three four).mp order).1
  obtain ⟨l,_,il,_⟩ := rpow_total w (turn_axis w turn) count
  refine ⟨sg,?_,⟨i,l,turn,particle_power_gain w pg.2 il⟩,target⟩
  obtain ⟨x,z,fx,nz⟩ := hit.2.1
  obtain ⟨R',a,kr,_,na,read⟩ := move
  obtain ⟨y,xy⟩ := kr.total x
  obtain ⟨b,gy⟩ := (particle_span w kc two three sg y).1
  exact ⟨y,b,gy,fun bo => ((am_zero w (read x y z b xy fx gy)).mp bo).elim na nz⟩

/-- Moving the label does not enlarge the list of measured
    positions. Conversely every transported line has a unit label
    at which the original scalar responses can be read. -/
theorem particle_orbit_transport (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    ResolvedLine Q e o K L F' ↔ ∃ j n G', SectionOrder Q e o K j ∧ rc_count Q e o n ∧ ShellProjection Q e o j n ∧
      PowerSpace Q e o K j G' ∧ (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧
      AxisWeight Q e o K L n G' ∧ SharedRay Q e o K L G' F' := by
  constructor
  · intro hit
    obtain ⟨j,order,power,_⟩ := particle_orbit_order w kc lp two three four hit
    obtain ⟨u,unit,line⟩ := hit.2.2.2
    obtain ⟨G',pg,live,fixed,move⟩ := particle_orbit_reference w kc lp two three power hit.2.1 unit line
    obtain ⟨n,cn,rep,weight⟩ := (particle_line_equiv w kc lp two three four order pg live).1.mp fixed
    exact ⟨j,n,G',order,cn,rep,pg,live,weight,move⟩
  rintro ⟨_,_,_,_,_,_,pg,live,weight,move⟩
  exact particle_orbit_preserve w kc lp two three four
    (particle_orbit_marked w kc lp pg live weight) sf move

#print axioms particle_orbit_marked
#print axioms particle_orbit_preserve
#print axioms particle_orbit_transport
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
