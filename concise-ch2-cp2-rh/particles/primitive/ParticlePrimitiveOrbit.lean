import ParticleContrastReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P R : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f x y a b : X}

/-- Moving a column and a test point together preserves their pairing
    for every representative of the measured value. -/
theorem particle_primitive_move (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R) (xy : R x y) :
    ∀ u v, R u v → ∀ a, ap_value Q e o u x a ↔ ap_value Q e o v y a := by
  intro u v uv a
  obtain ⟨move,_⟩ := hs_action_linear w kc lp kr
  refine ⟨fun ux => move uv xy ux,?_⟩
  intro vy
  obtain ⟨_,ux,_⟩ := ap_total w u x
  exact ap_compat w ux am_refl am_refl (ap_unique w (move uv xy ux) vy)

/-- Two labels lie in one orbit of the shared table actions exactly
    when their diagonal pairings have the same row. This includes zero. -/
theorem particle_primitive_orbit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b) :
    (∃ R, TableAction K R ∧ TableAction L R ∧ R x y) ↔ SameRow Q a b := by
  constructor
  · rintro ⟨_,kr,_,xy⟩
    exact ap_unique w ((particle_primitive_move w kc lp kr xy x y xy a).mp xx) yy
  intro ab
  exact (shell_orbit w kc lp xx (y:=y)).2.1.mp (ap_compat w yy am_refl am_refl (am_rev ab))

#print axioms particle_primitive_move
#print axioms particle_primitive_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
