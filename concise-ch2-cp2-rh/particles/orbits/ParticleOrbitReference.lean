import ParticleOrbitTests

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F' G' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t j u : X}

/-- Move the reference point to the given unit and pull the section
    back along that same motion. Conjugation transports every test
    fixing the reference point to one fixing the given unit. -/
theorem particle_orbit_reference (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : PowerSpace Q e o K j F') (live : ∃ x z, F' x z ∧ ¬ SameRow Q z o)
    (unit : ap_value Q e o u u e) (line : LineAt Q e o K L u F') :
    ∃ G', PowerSpace Q e o K j G' ∧ (∃ x z, G' x z ∧ ¬ SameRow Q z o) ∧
      UnitLine Q e o K L G' ∧ SharedRay Q e o K L G' F' := by
  have ee : ap_value Q e o e e e := ap_scalar w am_unit
  obtain ⟨R,kr,lr,eu⟩ := (particle_primitive_orbit w kc lp ee unit).mpr am_refl
  obtain ⟨G,sg,pull⟩ := particle_space_pull (particle_power_space w kc lp j) kr lr sf
  obtain ⟨y,b,fy,nb⟩ := live
  obtain ⟨x,xy⟩ := kr.onto y
  refine ⟨G,sg,⟨x,b,(pull x y b xy).mpr fy,nb⟩,?_,R,e,kr,lr,am_one_live w,?_⟩
  · intro S ks ls fix
    have left := action_chain (action_chain (hs_action_reverse kr) ks) kr
    have right := action_chain (action_chain (hs_action_reverse lr) ls) lr
    obtain ⟨h,gain⟩ := line _ left right ⟨e,⟨e,eu,fix⟩,eu⟩
    refine ⟨h,?_⟩
    intro p q a c pq gp gq
    obtain ⟨i,pi⟩ := kr.total p
    obtain ⟨k,qk⟩ := kr.total q
    exact gain i k a c ⟨q,⟨p,pi,pq⟩,qk⟩ ((pull p i a pi).mp gp) ((pull q k c qk).mp gq)
  intro p q a c pq gp fq
  have ac := particle_section_single w kc two three sf.1 ((pull p q a pq).mp gp) fq
  exact am_move w am_one_left am_refl am_refl ac

/-- A shared motion carries the unit and its line test together.
    The gain commutes with the common scalar on all evaluations,
    including blank ones. -/
theorem particle_orbit_push (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (move : SharedRay Q e o K L F' G') (unit : ap_value Q e o u u e)
    (line : LineAt Q e o K L u F') :
    ∃ v, ap_value Q e o v v e ∧ LineAt Q e o K L v G' := by
  obtain ⟨R,a,kr,lr,_,read⟩ := move
  obtain ⟨v,uv⟩ := kr.total u
  refine ⟨v,(particle_primitive_move w kc lp kr uv u v uv e).mp unit,?_⟩
  intro S ks ls fix
  have left := action_chain (action_chain kr ks) (hs_action_reverse kr)
  have right := action_chain (action_chain lr ls) (hs_action_reverse lr)
  obtain ⟨h,gain⟩ := line _ left right ⟨v,⟨v,uv,fix⟩,uv⟩
  refine ⟨h,?_⟩
  intro x y b c xy gx gy
  obtain ⟨p,px⟩ := kr.onto x
  obtain ⟨q,qy⟩ := kr.onto y
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf p).1
  obtain ⟨k,fk⟩ := (particle_span w kc two three sf q).1
  exact raq_cross w (read p x i b px fi gx) (gain p q i k ⟨y,⟨x,px,xy⟩,qy⟩ fi fk)
    (read q y k c qy fk gy)

#print axioms particle_orbit_reference
#print axioms particle_orbit_push
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
