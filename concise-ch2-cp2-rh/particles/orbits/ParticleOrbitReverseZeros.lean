import ParticleOrbitTests

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P F' G' R' : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f r t : X}

/-- Reversal interchanges the two arguments of a pairing and takes
    the adjoint on the section readings. Both operations preserve a
    blank comparison. Surjectivity up to rows suffices in reverse. -/
theorem particle_orbit_reverse_zeros (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rev : ReverseReading K L R') (cells : ∀ x y, R' x y → K x y e ∧ L x y e)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (fg : PartnerRead Q e o R' F' G') :
    FrameZeros Q e o F' ↔ FrameZeros Q e o G' := by
  have flip : ∀ {x y u v}, R' x u → R' y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o v u a :=
    (particle_reverse_pair w kc lp rev.1).mp rev
  have blank : ∀ x y, R' x y → (F' x o ↔ G' y o) := by
    intro x y xy
    constructor
    · intro fx
      obtain ⟨b,gy⟩ := (particle_span w kc two three sg y).1
      exact particle_section_rows w kc sg gy ((aq_star_zero w (fg x y o b xy fx gy)).mpr am_refl)
    intro gy
    obtain ⟨a,fx⟩ := (particle_span w kc two three sf x).1
    exact particle_section_rows w kc sf fx ((aq_star_zero w (fg x y a o xy fx gy)).mp am_refl)
  constructor
  · rintro ⟨x,y,basis,fx,fy⟩
    obtain ⟨u,xu⟩ := rev.1 x
    obtain ⟨v,yv⟩ := rev.1 y
    have uv := ap_swap w ((flip xu yv o).mp basis.2.2.2) am_star_zero
    exact ⟨u,v,⟨basis.1,(flip xu xu e).mp basis.2.1,(flip yv yv e).mp basis.2.2.1,uv⟩,
      (blank x u xu).mp fx,(blank y v yv).mp fy⟩
  rintro ⟨u,v,basis,gu,gv⟩
  obtain ⟨x,p,xp,pu⟩ := particle_partner_onto w kc lp rev cells u
  obtain ⟨y,q,yq,qv⟩ := particle_partner_onto w kc lp rev cells v
  have pp := ap_compat w basis.2.1 (am_rev pu) (am_rev pu) am_refl
  have qq := ap_compat w basis.2.2.1 (am_rev qv) (am_rev qv) am_refl
  have qp := ap_compat w (ap_swap w basis.2.2.2 am_star_zero) (am_rev qv) (am_rev pu) am_refl
  exact ⟨x,y,⟨basis.1,(flip xp xp e).mpr pp,(flip yq yq e).mpr qq,(flip xp yq o).mpr qp⟩,
    (blank x p xp).mpr (particle_partner_input w kc sg gu (am_rev pu)),
    (blank y q yq).mpr (particle_partner_input w kc sg gv (am_rev qv))⟩

#print axioms particle_orbit_reverse_zeros
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
