import AbcSmooth

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d x : X}

/-- The predecessor of the ceiling root of x+1 is the largest
    positive count whose dth power is at most x. -/
theorem abc_smooth_floor (w : rw_marked Q e o f M D P)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o) :
    ∃ J V, rc_count Q e o J ∧ (¬ SameRow Q J o) ∧ rpow_at Q e o J d V ∧
      Within Q e o V x ∧ ∀ j v, rc_count Q e o j → (¬ SameRow Q j o) →
        rpow_at Q e o j d v → Within Q e o v x → Within Q e o j J := by
  obtain ⟨z,xz⟩ := (an_group w).reversible.toProbeSum.total x e
  have ez : Smaller Q e o e z := ⟨x,hx,nx,an_swap w xz⟩
  obtain ⟨B,hB,⟨u,_,nu,eu⟩,J,V,Y,hJ,JB,JV,BY,Vz,zY⟩ :=
    abc_radix_exists w hd nd (rc_succ hx xz) ez
  have nJ : ¬ SameRow Q J o := fun Jo =>
    nu (am_trans (rc_injective w (an_swap w eu) JB am_refl) Jo)
  refine ⟨J,V,hJ,nJ,JV,abc_radix_previous w xz Vz,?_⟩
  intro j v hj _ jd vx
  refine abc_radix_previous w JB ((abc_order w hB hj).resolve_left ?_)
  intro Bj
  have Yv := abc_power_mono w hB hj Bj BY jd
  have lt : Smaller Q e o x z := ⟨e,count_one w,am_one_live w,xz⟩
  exact read_no_back w lt (within_trans w zY (within_trans w Yv vx))

#print axioms abc_smooth_floor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
