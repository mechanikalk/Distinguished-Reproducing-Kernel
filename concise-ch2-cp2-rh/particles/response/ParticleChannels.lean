import ParticleTransport
import ParticleTruncate

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop} {K : X → X → X → Prop}
variable {e o f r t k l b c d z B C D : X}

/-- Adjacent flux readings with unit initial coefficient and
    blank outgoing coefficient, all at the same label. -/
def RadialFlux (Q : X → X → Prop) (e o r t k l b c d : X) : Prop :=
  ZFlux Q e o l o e e b ∧ ZFlux Q e o l e r b c ∧
  ZFlux Q e o l r t c d ∧ ZFlux Q e o l t k d o

/-- Exactly the labels of orders observed in the compact section
    span admit a normalized flux through the cubic degrees. -/
theorem particle_channels (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k) :
    (∃ b c d, RadialFlux Q e o r t k l b c d) ↔
      ∃ j, SectionOrder Q e o K j ∧ ZLabel Q e o j l := by
  constructor
  · rintro ⟨b,c,d,flux⟩
    obtain ⟨_,_,_,path⟩ := (particle_flux_chain w two three four).mp flux
    exact (particle_truncate w kc two three four path).mp am_refl
  rintro ⟨j,order,label⟩
  have hj := ((particle_order_range w kc two three four).mp order).1
  have rl := am_star_axis w (rc_self w (zlabel_count w hj label))
  obtain ⟨b,c,d,h,pb,pc,pd,ph,blank⟩ := particle_flux_exists w two three four rl
  have ho := (particle_truncate w kc two three four ph).mpr ⟨j,order,label⟩
  exact ⟨b,c,d,(particle_flux_chain w two three four).mpr ⟨pb,pc,pd,blank ho⟩⟩

/-- A common label determines every coefficient row along the path. -/
theorem particle_channel_unique (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (four : IntrinsicSum Q t e k)
    (first : RadialFlux Q e o r t k l b c d)
    (second : RadialFlux Q e o r t k l B C D) :
    SameRow Q b B ∧ SameRow Q c C ∧ SameRow Q d D := by
  obtain ⟨pb,pc,pd,_⟩ := (particle_flux_chain w two three four).mp first
  obtain ⟨pB,pC,pD,_⟩ := (particle_flux_chain w two three four).mp second
  exact ⟨particle_path_single w pb pB am_refl,particle_path_single w pc pC am_refl,
    particle_path_single w pd pD am_refl⟩

/-- The comparison also runs backwards. The first reading after
    the initial unit already determines the label row. -/
theorem particle_channel_label (w : rw_marked Q e o f M D₀ P)
    (first : RadialFlux Q e o r t k l b c d)
    (second : RadialFlux Q e o r t k z B C D) (same : SameRow Q b B) :
    SameRow Q l z := by
  obtain ⟨u,a,m,h,v,_,eu,eb,om,ah,uh,le⟩ := first.1
  obtain ⟨U,A,N,H,V,_,eU,eB,oN,AH,UH,ze⟩ := second.1
  have aA := am_congr w eb eB am_refl same
  have mN := am_congr w om oN am_refl am_refl
  have hH := (an_group w).cancel ((ag_rows w aA am_refl am_refl).mp ah) AH mN
  have vV := am_congr w uh UH ((an_group w).single eu eU) hH
  exact (am_cancel w (am_one_live w) (aq_comm w le am_unit) (aq_comm w ze am_unit)).mpr vV

#print axioms RadialFlux
#print axioms particle_channels
#print axioms particle_channel_unique
#print axioms particle_channel_label
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
