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
variable {K L : X → X → X → Prop} {F' G' H' : X → X → Prop}
variable {e o f a r t : X}

/-- Row agreement acts on both tables and leaves every section unchanged. -/
theorem particle_orbit_refl (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F') :
    SharedRay Q e o K L F' F' := by
  obtain ⟨kr,lr⟩ := section_rows w kc lp
  refine ⟨SameRow Q,e,kr,lr,am_one_live w,?_⟩
  intro x y u v xy fu fv
  have uv := particle_section_single w kc two three sf (particle_partner_input w kc sf fu xy) fv
  exact am_move w am_one_left am_refl am_refl uv

/-- An actual pair of readings puts the multiplier on the scalar
    axis. Reverse both table actions and invert that multiplier. -/
theorem particle_orbit_symm (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (move : SharedRay Q e o K L F' G') : SharedRay Q e o K L G' F' := by
  obtain ⟨R',a,kr,lr,na,read⟩ := move
  obtain ⟨p,ep⟩ := kr.total e
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf e).1
  obtain ⟨l,gl⟩ := (particle_span w kc two three sg p).1
  have ra := ad_axis w (read e p i l ep fi gl)
  obtain ⟨b,_,nb,_,_,ba,_⟩ := am_inverse w ra na
  refine ⟨Reverse R',b,hs_action_reverse kr,hs_action_reverse lr,nb,?_⟩
  intro y x v u xy gv fu
  exact particle_reassociate w ba (read x y u v xy fu gv) am_one_left

/-- Compose the motions through a common point. Evaluating the middle
    section there connects the two products at every input. -/
theorem particle_orbit_trans (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (fg : SharedRay Q e o K L F' G') (gh : SharedRay Q e o K L G' H') :
    SharedRay Q e o K L F' H' := by
  obtain ⟨R',a,kr,lr,na,first⟩ := fg
  obtain ⟨S',b,ks,ls,nb,second⟩ := gh
  obtain ⟨p,ep⟩ := kr.total e
  obtain ⟨q,pq⟩ := ks.total p
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf e).1
  obtain ⟨j,gj⟩ := (particle_span w kc two three sg p).1
  obtain ⟨k,hk⟩ := (particle_span w kc two three sh q).1
  obtain ⟨c,ab,_⟩ := am_total w (ad_axis w (first e p i j ep fi gj)) b
  have ba := aq_comm w ab (ad_axis w (second p q j k pq gj hk))
  have nc : ¬ SameRow Q c o := fun co => nb (((am_zero w ab).mp co).resolve_left na)
  refine ⟨Chain R' S',c,action_chain kr ks,action_chain lr ls,nc,?_⟩
  rintro x z u v ⟨y,xy,yz⟩ fu hv
  obtain ⟨l,gl⟩ := (particle_span w kc two three sg y).1
  exact am_compose w ba (first x y u l xy fu gl) (second y z l v yz gl hv)

/-- A live output rules out a blank ratio. A single ratio on all
    points then suffices for the identity motion on both tables. -/
theorem particle_orbit_ratio (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (liveG : ∃ x z, G' x z ∧ ¬ SameRow Q z o)
    (ratio : SectionRatio Q e o F' G' a) : SharedRay Q e o K L F' G' := by
  obtain ⟨x,z,gz,nz⟩ := liveG
  obtain ⟨u,fu⟩ := (particle_span w kc two three sf x).1
  have na : ¬ SameRow Q a o := fun ao => nz ((am_zero w (ratio x u z fu gz)).mpr (.inl ao))
  obtain ⟨kr,lr⟩ := section_rows w kc lp
  exact ⟨SameRow Q,a,kr,lr,na,fun p q b c pq fb gc =>
    ratio p b c fb (particle_partner_input w kc sg gc (am_rev pq))⟩

#print axioms particle_orbit_refl
#print axioms particle_orbit_symm
#print axioms particle_orbit_trans
#print axioms particle_orbit_ratio

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
