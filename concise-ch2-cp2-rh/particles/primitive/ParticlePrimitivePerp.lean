import ParticleContrastReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f y z : X}

/-- Every nonzero perpendicular label spans the whole perpendicular line.
    Against a frame completed at y, the first reading vanishes and the
    second recovers a scalar multiple of its companion. The coefficient
    of the given nonzero label is live, so it can replace the companion. -/
theorem particle_primitive_perp (w : rw_marked Q e o f M D₀ P)
    (ny : ¬ SameRow Q y o) (nz : ¬ SameRow Q z o)
    (yz : ap_value Q e o y z o) (x : X) :
    ap_value Q e o y x o ↔ ∃ a, am_mul Q e o a z x := by
  constructor
  · intro yx
    obtain ⟨n,yy,_⟩ := ap_total w y y
    have live := fun no => ny ((ah_anisotropic w yy).mp no)
    obtain ⟨v,basis,_⟩ := frame_complete w yy live
    have along : ∀ p, ap_value Q e o y p o → ∃ b, am_mul Q e o b v p := by
      intro p yp
      obtain ⟨c,pv,_⟩ := ap_total w p v
      obtain ⟨b,bn⟩ := ap_divide w yy.1 pv.1 live
      obtain ⟨u,bv,_⟩ := am_total w (ad_axis w bn) v
      have vy := ap_swap w basis.2.2.2 am_star_zero
      have uy := ap_linear w vy bv (am_zero_right w (ad_axis w bn))
      have uv := ap_linear w basis.2.2.1 bv bn
      have up := frame_separates w basis uy (ap_swap w yp am_star_zero) uv pv
      exact ⟨b,am_move w bv am_refl am_refl up⟩
    obtain ⟨b,bz⟩ := along z yz
    obtain ⟨c,cx⟩ := along x yx
    have nb := fun bo => nz ((am_zero w bz).mpr (.inl bo))
    obtain ⟨a,ab⟩ := ap_divide w (ad_axis w bz) (ad_axis w cx) nb
    exact ⟨a,particle_reassociate w ab bz cx⟩
  rintro ⟨a,az⟩
  have xy := ap_linear w (ap_swap w yz am_star_zero) az (am_zero_right w (ad_axis w az))
  exact ap_swap w xy am_star_zero

#print axioms particle_primitive_perp
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
