import ParticleLineMotion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' : X → X → Prop}
variable {e o f : X}

/-- Test a scalar on the entire line perpendicular to the unit. -/
def AxisPhase (Q : X → X → Prop) (e o : X) (R' : X → X → Prop) (s : X) : Prop :=
  ∀ u v, ap_value Q e o u e o → R' u v → am_mul Q e o s u v

/-- The perpendicular line alone detects the unit phase acting on the
    whole plane. Cancellation takes place only at the live frame point f. -/
theorem particle_line_axis (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (kr : TableAction K R') (fix : R' e e) (s : X) :
    AxisPhase Q e o R' s ↔ NormAt Q e o s e ∧
      ∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o s b c →
        FramePoint Q e o f z a c := by
  have basis := particle_primitive_basis w
  have nf := fun fo => basis.1 ((ah_anisotropic w basis.2.2.1).mpr fo)
  have restrict : ∀ t, NormAt Q e o t e →
      (∀ x z a b c, R' x z → FramePoint Q e o f x a b → am_mul Q e o t b c →
        FramePoint Q e o f z a c) → AxisPhase Q e o R' t := by
    rintro t ⟨_,_,prod⟩ motion u v ue uv
    obtain ⟨b,bf⟩ := (particle_primitive_perp w basis.1 nf basis.2.2.2 u).mp
      (ap_swap w ue am_star_zero)
    have point : FramePoint Q e o f u o b :=
      ⟨am_null w,ad_axis w bf,u,bf,((an_group w).reversible.toProbeSum.zero (ra_origin w) u).1⟩
    obtain ⟨c,tb,_⟩ := am_total w (ad_axis w prod) b
    obtain ⟨_,_,_,cf,oq⟩ := motion u v o b c uv point tb
    have qv := (rc_add_zero w am_refl).mp (an_swap w oq)
    exact particle_reassociate w tb bf (am_move w cf am_refl am_refl qv)
  constructor
  · intro axis
    obtain ⟨t,unit,motion⟩ := particle_line_motion w kc lp kr fix
    obtain ⟨v,fv⟩ := kr.total f
    have fe := ap_swap w basis.2.2.2 am_star_zero
    have ts := particle_action_cancel w nf (restrict t unit motion f v fe fv) (axis f v fe fv)
    obtain ⟨a,ta,prod⟩ := unit
    refine ⟨⟨a,am_star_move w ta ts am_refl,am_move w prod ts am_refl am_refl⟩,?_⟩
    intro x z a b c xz point sb
    exact motion x z a b c xz point (am_move w sb (am_rev ts) am_refl am_refl)
  exact fun h => restrict s h.1 h.2

#print axioms AxisPhase
#print axioms particle_line_axis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
