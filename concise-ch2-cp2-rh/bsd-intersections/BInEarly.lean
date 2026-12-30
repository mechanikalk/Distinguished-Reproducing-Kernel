import BPoReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F : X → X → Prop}
variable {e o f r t x a v : X}

/-- For each earlier hit d, the positive gap from d to x is another
    multiple of d. Thus d at least r would force x at least r+r. -/
theorem bin_early (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (rr : IntrinsicSum Q r r t)
    (zero : ∀ d u, rc_count Q e o d → ¬ SameRow Q d o →
      Smaller Q e o d r → F d u → SameRow Q u o)
    (xt : Smaller Q e o x t) (ax : IntrinsicSum Q a e x)
    (scan : BOScan Q e o F x a v) : SameRow Q v o := by
  refine scan (fun i z => Smaller Q e o i x → SameRow Q z o)
    (fun _ _ _ zo _ => zo) ?_ ⟨e,count_one w,am_one_live w,ax⟩
  intro i d b z hi ih id' step dx
  have bo := ih (read_smaller_back w id' dx)
  rcases step with ⟨div,u,du,bu⟩|⟨_,bz⟩
  · have hd := rc_succ hi id'
    have dr : Smaller Q e o d r := by
      refine (bsp_compare w hr (.inl hd)).resolve_left ?_
      intro rd
      obtain ⟨m,hm,nm,dm⟩ := dx
      have le := divisor_within w hd nm (cd_diff w hd hm (cd_self w hd) div dm)
      exact read_no_back w xt (bds_harmonic_add w rd (within_trans w rd le) rr dm)
    have uo := zero d u hd (roc_live w hi id') dr du
    exact am_trans (am_rev ((rc_add_zero w uo).mp bu)) bo
  exact am_trans (am_rev bz) bo

#print axioms bin_early
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
