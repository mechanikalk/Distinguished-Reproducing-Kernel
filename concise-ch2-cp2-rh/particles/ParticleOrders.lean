import ParticleRay

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {e o f a b c d j l r t u v x y : X}

/-- Two scalar actions agreeing on the same nonzero component have
    the same multiplier. The component need not lie on the axis. -/
theorem particle_action_cancel (w : rw_marked Q e o f M D₀ P)
    (live : ¬ SameRow Q x o)
    (ax : am_mul Q e o a x y) (bx : am_mul Q e o b x y) : SameRow Q a b := by
  obtain ⟨k,ak⟩ := (an_group w).reversible.onto a b
  obtain ⟨z,kx,_⟩ := am_total w (az_diff_axis w (ad_axis w ax) (ad_axis w bx) ak) x
  have yz := ad_right w (an_group w) ak ax kx bx
  have zo := (an_group w).cancel yz ((an_group w).reversible.toProbeSum.zero (ra_origin w) y).2 am_refl
  exact (rc_add_zero w (((am_zero w kx).mp zo).resolve_right live)).mp ak

/-- A live value requires at least one live component, for every
    scalar displacement, even when contributions cancel in pairs. -/
theorem particle_ray_live (w : rw_marked Q e o f M D₀ P)
    (live : ¬ SameRow Q x o) (sum : RayValue Q e o r a b c d x) :
    ¬ SameRow Q a o ∨ ¬ SameRow Q b o ∨ ¬ SameRow Q c o ∨ ¬ SameRow Q d o := by
  rcases ro_cases w a with ao|na
  · rcases ro_cases w b with bo|nb
    · rcases ro_cases w c with co|nc
      · refine .inr (.inr (.inr ?_))
        intro dz
        obtain ⟨_,_,_,_,_,_,_,tc,td,au,bv,rh,gk⟩ := sum
        have uo := (am_zero w tc).mpr (.inr co)
        have vo := (am_zero w td).mpr (.inr dz)
        have go := am_trans (am_rev ((rc_add_zero w uo).mp au)) ao
        have ho := am_trans (am_rev ((rc_add_zero w vo).mp bv)) bo
        have ko := (am_zero w rh).mpr (.inr ho)
        exact live (am_trans (am_rev ((rc_add_zero w ko).mp gk)) go)
      exact .inr (.inr (.inl nc))
    exact .inr (.inl nb)
  exact .inl na

/-- Any nonzero component fixes the common doubling order.
    The four possible orders are rows of the recovered counts. -/
theorem particle_orders (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (rr : am_mul Q e o r r u) (ru : am_mul Q e o r u v)
    (pow : rpow_at Q e o r j l) (live : ¬ SameRow Q x o)
    (sum : RayValue Q e o e a b c d x)
    (a0 : am_mul Q e o l a a)
    (a1 : ∃ y, am_mul Q e o l b y ∧ am_mul Q e o r b y)
    (a2 : ∃ y, am_mul Q e o l c y ∧ am_mul Q e o u c y)
    (a3 : ∃ y, am_mul Q e o l d y ∧ am_mul Q e o v d y) :
    SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t := by
  have one := rpow_one w (ad_axis w rr)
  have square := rpow_succ one two rr
  rcases particle_ray_live w live sum with na|nb|nc|nd
  · exact .inl ((rpow_faithful w two pow (rpow_zero (ad_axis w rr))).mp
      (particle_action_cancel w na a0 am_one_left))
  · obtain ⟨_,lb,rb⟩ := a1
    exact .inr (.inl ((rpow_faithful w two pow one).mp (particle_action_cancel w nb lb rb)))
  · obtain ⟨_,lc,uc⟩ := a2
    exact .inr (.inr (.inl ((rpow_faithful w two pow square).mp
      (particle_action_cancel w nc lc uc))))
  obtain ⟨_,ld,vd⟩ := a3
  exact .inr (.inr (.inr ((rpow_faithful w two pow (rpow_succ square three ru)).mp
    (particle_action_cancel w nd ld vd))))

#print axioms particle_action_cancel
#print axioms particle_ray_live
#print axioms particle_orders
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
