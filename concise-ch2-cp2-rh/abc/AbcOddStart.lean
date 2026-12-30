import AbcFaceOutside

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b c d h t x : X}

/-- Squaring three in 1+2=3 gives 1+2(3+1)=3².
    Here the factor 3+1 agrees with the supplied square of two. -/
theorem abc_odd_start (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (three : IntrinsicSum Q d e t)
    (dd : am_mul Q e o d d h) (dh : am_mul Q e o d h b)
    (tt : am_mul Q e o t t c) : IntrinsicSum Q e b c := by
  have hd := rc_succ (count_one w) two
  have et := az_rotate w two (an_swap w three) ((ri_double w two).mp dd)
  obtain ⟨q,_,dt⟩ := cd_mul w hd (rc_succ hd three)
  have dq := ag_distrib w et (am_one_right w (cd_axis w hd)) dt dh
  have tq := ad_right w (an_group w) (an_swap w three) am_one_left dt tt
  exact az_rotate w (an_swap w three) dq tq

/-- The predecessor of b is the gap between 1+b and twice b. -/
theorem abc_double_ceiling (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (eb : IntrinsicSum Q e b c) (db : am_mul Q e o d b x) : Within Q e o c x := by
  obtain ⟨g,hg,ge⟩ := (rc_cases hb).resolve_left nb
  exact ⟨g,hg,an_swap w (az_rotate w ge eb ((ri_double w two).mp db))⟩

#print axioms abc_odd_start
#print axioms abc_double_ceiling
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
