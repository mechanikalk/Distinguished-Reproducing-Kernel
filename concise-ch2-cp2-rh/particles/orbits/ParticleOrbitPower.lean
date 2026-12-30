import ParticleOrbitTests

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

/-- Use only scalar responses to a whole turn and to shared motions
    fixing some unit label. No order, chart, or zero pattern enters. -/
def ResolvedLine (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (F' : X → X → Prop) : Prop :=
  SectionSpan Q e o (fun _ => True) K F' ∧
  (∃ x z, F' x z ∧ ¬ SameRow Q z o) ∧
  (∃ i h, Turn Q e o i ∧ SectionGain Q e o F' i h) ∧
  ∃ u, ap_value Q e o u u e ∧ LineAt Q e o K L u F'

theorem particle_orbit_power (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : PowerSpace Q e o K j F') (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') : PowerSpace Q e o K j G' := by
  obtain ⟨R',a,kr,_,_,read⟩ := move
  refine ⟨sg,?_⟩
  intro s x y b sx gx
  obtain ⟨p,px⟩ := kr.onto x
  obtain ⟨q,qy⟩ := kr.onto y
  have sp := (hs_action_linear w kc lp (hs_action_reverse kr)).2.2.2 px qy sx
  obtain ⟨z,fz⟩ := (particle_span w kc two three sf.1 p).1
  obtain ⟨h,t,pow,hz,ft⟩ := sf.2 s p q z sp fz
  obtain ⟨c,gc⟩ := (particle_span w kc two three sg y).1
  have az := read p x z b px fz gx
  obtain ⟨l,ah,_⟩ := am_total w (ad_axis w az) h
  have lz := am_compose w ah hz (read q y t c qy ft gc)
  exact ⟨h,c,pow,particle_reassociate w (aq_comm w ah (rpow_axis w pow)) az lz,gc⟩

theorem particle_orbit_order (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (hit : ResolvedLine Q e o K L F') :
    ∃ j, SectionOrder Q e o K j ∧ PowerSpace Q e o K j F' ∧
      ∀ k, PowerSpace Q e o K k F' → SameRow Q k j := by
  obtain ⟨sec,⟨x,z,fx,nz⟩,⟨i,h,turn,gain⟩,_⟩ := hit
  obtain ⟨j,order,pow⟩ := (particle_phase_live w kc lp two three i h turn).mp
    ⟨F',x,z,⟨sec,gain⟩,fx,nz⟩
  have sf : PowerSpace Q e o K j F' :=
    ⟨sec,(particle_phase_grade w kc lp two three four turn order sec).mpr ⟨h,pow,gain⟩⟩
  exact ⟨j,order,sf,fun _ other => particle_order_separate w kc two three other sf fx nz⟩

#print axioms ResolvedLine
#print axioms particle_orbit_power
#print axioms particle_orbit_order
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
