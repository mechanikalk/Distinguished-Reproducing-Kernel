import RHMotion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

/-- The adjoint sum at a point and at its quarter-turn determine the
    point. Adding i times the first sum to the second produces 2 i a. -/
theorem trace_separate (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (aa : am_star Q e o a u) (bb : am_star Q e o b v)
    (ia : am_mul Q e o i a x) (ib : am_mul Q e o i b y)
    (xx : am_star Q e o x r) (yy : am_star Q e o y s)
    (au : IntrinsicSum Q a u c) (bv : IntrinsicSum Q b v c)
    (xr : IntrinsicSum Q x r d) (ys : IntrinsicSum Q y s d) : SameRow Q a b := by
  have g := an_group w
  have ri := turn_axis w hi
  obtain ⟨j,rj,ij,_,_⟩ := am_star_total w ri
  obtain ⟨neg,inv⟩ := turn_star w hi ij
  obtain ⟨k,ic,_⟩ := am_total w ri c
  obtain ⟨h,kd⟩ := g.reversible.toProbeSum.total k d
  have double : ∀ {a u x r : X}, am_star Q e o a u → am_mul Q e o i a x →
      am_star Q e o x r → IntrinsicSum Q a u c → IntrinsicSum Q x r d →
      IntrinsicSum Q x x h := by
    intro a u x r star mul adj sum rot
    obtain ⟨l,iu,_⟩ := am_total w ri u
    obtain ⟨m,ju,_⟩ := am_total w rj u
    have mr := am_star_congr w (ac_star_product w ij star mul ju) adj am_refl
    have lr := ad_right w g neg iu (am_move w ju am_refl am_refl mr) am_zero_left
    obtain ⟨p,xp⟩ := g.reversible.toProbeSum.total x x
    have ph := raq_medial w (ag_distrib w sum mul iu ic) rot xp lr kd
    exact (ag_rows w am_refl am_refl ((rc_add_zero w am_refl).mp ph)).mp xp
  have live : ¬ SameRow Q i o := fun io => am_one_live w ((am_zero w inv).mpr (.inl io))
  exact (am_cancel w live ia ib).mpr
    (ri_half_unique w (double aa ia xx au xr) (double bb ib yy bv ys) am_refl)

#print axioms trace_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
