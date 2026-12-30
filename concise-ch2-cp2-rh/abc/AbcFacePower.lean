import AbcRightLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d k m q r v : X}

/-- At every index k at least two, q² divides the positive power q^k.
    The cutoff q^k ≤ r² therefore forces q ≤ r. -/
theorem abc_face_power (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rr : am_mul Q e o r r v) (hk : rc_count Q e o k) (dk : Within Q e o d k)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o) (qm : rpow_at Q e o q k m)
    (mv : Within Q e o m v) : Within Q e o q r := by
  obtain ⟨j,hj,dj⟩ := dk
  obtain ⟨x,hx,qq⟩ := cd_mul w hq hq
  have qd := rpow_succ (rpow_one w (cd_axis w hq)) two qq
  obtain ⟨p,qj,hp,_⟩ := abc_power w hq nq hj
  obtain ⟨_,_,_,live,unique⟩ := abc_power w hq nq hk
  have nm : ¬ SameRow Q m o := fun mo => live (am_trans (unique m qm) mo)
  have xm := divisor_within w hx nm
    (show CountDvd Q e o x m from ⟨p,hp,(rpow_add_iff w qd qj dj).mp qm⟩)
  refine (abc_order w hq hr).resolve_right ?_
  intro rq
  have rd := rpow_succ (rpow_one w (cd_axis w hr)) two rr
  have vx := abc_power_strict w hr nr hq nq rq (roc_live w (count_one w) two) rd qd
  exact read_no_back w vx (within_trans w xm mv)

#print axioms abc_face_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
